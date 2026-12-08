import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0045
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0045
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,6738,2,0),[(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(0,339962099171409),(-5381801554707744,-5011795176810207),(679924198342819,1359848396685639),(-1076360310941549,-480766826269174)]),((625,6803,3,0),[(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(5439393586742556,6119317785085375),(-5381801554707744,-4843621399236970),(339962099171409,679924198342819),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,-137431125652897)]),((625,6803,4,0),[(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(6119317785085375,6799241983428195),(-5381801554707744,-4843621399236970),(339962099171409,679924198342819),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,-137431125652897)]),((625,7196,0,0),[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-12813689938382541,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,7196,1,0),[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12638835701266046,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,7333,0,0),[(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,8842797190035550),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12868090539577415,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((625,7585,0,0),[(64847179393594037,66026219018932111),(313035020527258482,314803579965265592),(7074237752028440,7295307681779328),(11558711371827932,12238635570170752),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-12439025037030454,-11839963420357035),(1019886297514229,1359848396685639),(-3229080932824647,-2152720621883098)]),((625,7585,2,0),[(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(7074237752028440,7958517471031995),(11558711371827932,12238635570170752),(-6853456135598497,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(679924198342819,1359848396685639),(-3217901197109662,-2152720621883098)]),((625,7602,0,0),[(64847179393594037,66026219018932111),(334257733783343802,336026293221350912),(7074237752028440,7295307681779328),(10878787173485113,11558711371827932),(-7342877799487567,-6458161865649292),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]),((625,7602,1,0),[(64847179393594037,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,8842797190035550),(10878787173485113,10936857667944339),(-6462777875123361,-6458161865649292),(3425696563340595,4079545190056917),(-7464667383202652,-7086462292255480),(679924198342819,1359848396685639),(-2649023065426849,-2152720621883098)]),((625,7602,2,0),[(64847179393594037,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,8842797190035550),(10878787173485113,11558711371827932),(-6970644121358320,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]),((625,7609,0,0),[(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,7958517471031995),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-14124438470634721,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((625,7609,4,0),[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-4567648019831108),(5439393586742556,8159090380113834),(-14002497565972157,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((625,7609,5,0),[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-4733382647846163),(8159090380113834,10878787173485113),(-13786030788874698,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L6738S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6738S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6738S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L6803S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6803S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6803S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L6803S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6803S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6803S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L7196S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7196S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7196S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L7196S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7196S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7196S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L7333S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7333S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7333S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L7585S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7585S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7585S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L7585S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7585S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7585S1O0.localLedger at h
  simp at h
theorem linksP625L7585S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7585S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7585S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L7602S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7602S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7602S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L7602S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7602S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7602S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L7602S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7602S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7602S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L7609S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7609S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7609S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L7609S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7609S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7609S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L7609S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7609S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7609S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L7609S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7609S16O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7609S16O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0045
