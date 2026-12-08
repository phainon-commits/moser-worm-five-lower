import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0047
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0047
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,6237,0,0),[(9432317002704587,11790396253380733),(427991383997720636,431528502873734856),(10611356628042660,11495636347046215),(-14958332363542032,-13598483966856393),(10763603109415485,11301783264886259),(-13598483966856393,-10903598764840192),(13098210069017239,14398490794583530),(-5439393586742557,-4079545190056918),(913421517575164,2152720621883097)]),((783,6237,2,0),[(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-15727125462827805,-13598483966856393),(12916323731298582,14984291652226150),(-5439393586742557,-4079545190056918),(1220865330601149,2152720621883097)]),((783,6237,3,0),[(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15045737324390112),(-5439393586742557,-4079545190056918),(468414713499192,2152720621883097)]),((783,6237,4,0),[(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(11278964066006328,12916323731298582),(-5439393586742557,-4079545190056918),(467671799704661,2152720621883097)]),((783,6237,5,0),[(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(569273007298140,2152720621883097)]),((783,6374,0,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(10611356628042660,11495636347046215),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(10853238432943025,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((783,6374,1,0),[(9432317002704587,14148475504056880),(445676978377791737,452751216129820178),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(9820068002715930,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((783,6374,2,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,16417231128992206),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((783,6374,3,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,16599373271169698),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((783,6438,0,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(1614540466412322,2152720621883097),(-21493344914240668,-16318180760227671),(4305441243766194,7520288640040528),(-5439393586742557,-2719696793371279),(0,2609532621590303)]),((783,6438,1,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(1076360310941548,1614540466412322),(-21314383394264011,-16318180760227671),(4305441243766194,6909836158901593),(-5439393586742557,-2719696793371279),(0,2406111151317471)]),((783,6444,0,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(3767261088295419,4305441243766194),(-21452299467524784,-16318180760227671),(5564791814767060,8610882487532388),(-5439393586742557,-2719696793371279),(0,3158006924945336)]),((783,6457,0,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(5919981710178516,6458161865649291),(-20386747075112984,-16318180760227671),(8610882487532388,11670504135306159),(-5439393586742557,-2719696793371279),(0,3257150248006181)]),((783,6457,1,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(5381801554707742,5919981710178516),(-20219271535625972,-16318180760227671),(8610882487532388,11059881598245294),(-5439393586742557,-2719696793371279),(0,3054760642479972)]),((783,6457,2,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(5919981710178516,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,11429955710281225),(-5439393586742557,-2719696793371279),(0,3699270424864993)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L6237S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6237S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6237S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L6237S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6237S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6237S1O0.localLedger at h
  simp at h
theorem linksP783L6237S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6237S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6237S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L6237S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6237S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6237S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L6237S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6237S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6237S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L6237S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6237S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6237S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L6374S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6374S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6374S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L6374S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6374S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6374S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L6374S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6374S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6374S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L6374S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6374S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6374S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L6438S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6438S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6438S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L6438S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6438S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6438S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L6444S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6444S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6444S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L6457S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6457S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6457S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L6457S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6457S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6457S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L6457S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6457S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6457S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0047
