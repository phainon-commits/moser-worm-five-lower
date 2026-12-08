import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0040
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0040
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,5833,0,0),[(62489100142917890,63668139768255964),(333815593923842024,334257733783343802),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-7265432098855454),(1359848396685639,2719696793371278),(-3949250468373552,-2152720621883098)]),((625,5833,1,0),[(62489100142917890,63668139768255964),(333373454064340247,334257733783343802),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-4247349852604698,-2152720621883098)]),((625,5833,3,0),[(62489100142917890,63668139768255964),(333373454064340247,334257733783343802),(0,3537118876014220),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,-55015973047957)]),((625,5844,5,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(11558711371827932,12238635570170752),(-6959039966414452,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)]),((625,5844,10,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,1768559438007110),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6647669735089339),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,5844,11,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,1768559438007110),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6647669735089339),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,5844,14,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6838827002856916),(0,1359848396685639),(-1076360310941549,0)]),((625,5844,15,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6838827002856916),(0,1359848396685639),(-1076360310941549,0)]),((625,5844,18,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6670181248042728),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((625,5844,19,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6670181248042728),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((625,5844,24,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6556356190196656),(0,1359848396685639),(-1076360310941549,0)]),((625,5844,25,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6556356190196656),(0,1359848396685639),(-1076360310941549,0)]),((625,5862,5,0),[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7264993628395732,-6458161865649292),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5863,8,0),[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(12238635570170752,13598483966856391),(-6990243786936636,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5863,9,0),[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7264993628395732,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5863,10,0),[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7387393539932318,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L5833S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5833S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5833S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L5833S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5833S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5833S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L5833S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5833S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5833S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L5844S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5844S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5844S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L5844S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5844S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5844S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L5844S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5844S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5844S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L5844S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5844S14O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5844S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L5844S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5844S15O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5844S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L5844S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5844S18O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5844S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L5844S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5844S19O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5844S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L5844S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5844S24O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5844S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L5844S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5844S25O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5844S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L5862S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5862S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5862S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L5863S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5863S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5863S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L5863S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5863S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5863S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L5863S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5863S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5863S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0040
