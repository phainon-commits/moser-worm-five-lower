import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0037
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0037
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,5218,8,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8906551369116635),(2719696793371278,5439393586742556),(-2152720621883098,-263673868679526)]),((625,5218,9,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8906724307342326),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,5218,10,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8879375568101171),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,5283,3,0),[(66026219018932111,68384298269608258),(315687859684269147,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-7094764047664591,-6458161865649292),(9858900875970883,10198862975142293),(-10763603109415486,-9966318977879070),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5284,1,0),[(66026219018932111,66615738831601147),(314803579965265592,316572139403272702),(3537118876014220,5305678314021330),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(9858900875970883,10198862975142293),(-11760930651216235,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5287,3,0),[(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8118627519045748,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-9270257751567434),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((625,5287,5,0),[(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7084948362204745,-6458161865649292),(9518938776799473,10198862975142293),(-10763603109415486,-9655804070195188),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,5287,6,0),[(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5134985560153389),(9518938776799473,10198862975142293),(-12671871946404614,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,5287,7,0),[(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5439315043965055),(9518938776799473,10198862975142293),(-11886112706458625,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((625,5287,8,0),[(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5134985560153389),(9518938776799473,10198862975142293),(-12671871946404614,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5287,9,0),[(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5283405468897071),(9518938776799473,10198862975142293),(-12055896250682672,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,5290,1,0),[(66026219018932111,70742377520284405),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-4429343556138470),(10198862975142293,10878787173485113),(-12615196486965963,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((625,5291,0,0),[(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(10198862975142293,10878787173485113),(-10763603109415486,-8995456749216571),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5404,4,0),[(64847179393594037,66026219018932111),(312150740808254927,313035020527258482),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(10878787173485113,11558711371827932),(-12827639568012344,-11839963420357035),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,5405,2,0),[(64847179393594037,66026219018932111),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(10878787173485113,11558711371827932),(-12874012232655452,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L5218S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5218S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5218S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L5218S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5218S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5218S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L5218S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5218S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5218S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L5283S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5283S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5283S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L5284S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5284S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5284S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L5287S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5287S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5287S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L5287S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5287S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5287S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L5287S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5287S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5287S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L5287S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5287S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5287S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L5287S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5287S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5287S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L5287S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5287S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5287S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L5290S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5290S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5290S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L5291S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5291S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5291S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L5398S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5398S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5398S0O0.localLedger at h
  simp at h
theorem linksP625L5404S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5404S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5404S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L5405S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5405S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5405S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0037
