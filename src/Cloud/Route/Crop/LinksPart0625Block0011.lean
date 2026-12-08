import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0011
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,1905,1,0),[(62489100142917890,63078619955586927),(310382181370247816,311266461089251372),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-5919981710178518,-5785436671310825),(4079545190056917,5439393586742556),(-10763603109415486,-9726665508172087),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,1919,0,0),[(64847179393594037,65436699206263074),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-6458161865649292,-6189071787913905),(2719696793371278,4079545190056917),(-10763603109415486,-9890716870790416),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((625,1919,1,0),[(64847179393594037,65436699206263074),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-6458161865649292,-6189071787913905),(2719696793371278,4079545190056917),(-10763603109415486,-9890716870790416),(0,1359848396685639),(-2152720621883098,0)]),((625,1919,2,0),[(64847179393594037,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-10763603109415486,-9158249265667058),(0,2719696793371278),(-2152720621883098,0)]),((625,1919,3,0),[(64847179393594037,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-10763603109415486,-9562634321680088),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1919,4,0),[(64847179393594037,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-10763603109415486,-9538269487408043),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1919,5,0),[(64847179393594037,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-10763603109415486,-9182577350566143),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1919,6,0),[(64847179393594037,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-10763603109415486,-9158212516294098),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1919,7,0),[(64847179393594037,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-10763603109415486,-9182613379363162),(0,2719696793371278),(-2152720621883098,0)]),((625,1919,8,0),[(64847179393594037,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-10763603109415486,-9158249265667058),(0,2719696793371278),(-2152720621883098,0)]),((625,1919,9,0),[(64847179393594037,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-10763603109415486,-9519382471434762),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1919,10,0),[(64847179393594037,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-10763603109415486,-9501162708782272),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1926,0,0),[(63668139768255964,64257659580925000),(309940041510746038,310382181370247816),(5305678314021330,7074237752028440),(12918559768513571,13258521867684981),(-6458161865649292,-6189071787913905),(4759469388399736,5439393586742556),(-10763603109415486,-10031564967552592),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,1927,1,0),[(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-10763603109415486,-9972635546572435),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,1931,0,0),[(64847179393594037,65436699206263074),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(-6458161865649292,-6189071787913905),(4079545190056917,5439393586742556),(-10763603109415486,-10034516446604386),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((625,1931,1,0),[(64847179393594037,66026219018932111),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-10763603109415486,-9419865890036801),(2719696793371278,5439393586742556),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L1905S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1905S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1905S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L1919S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1919S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1919S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L1919S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1919S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1919S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L1919S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1919S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1919S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L1919S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1919S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1919S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L1919S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1919S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1919S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L1919S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1919S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1919S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L1919S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1919S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1919S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L1919S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1919S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1919S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L1919S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1919S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1919S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L1919S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1919S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1919S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L1919S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1919S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1919S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L1926S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1926S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1926S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L1927S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1927S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1927S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L1931S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1931S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1931S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L1931S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1931S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1931S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0011
