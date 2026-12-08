import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0593Block0009
import Cloud.Route.Crop.Target0593
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0593Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((593,2275,0,0),[(66026219018932111,67205258644270184),(337794852659358022,339563412097365133),(0,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-4305441243766195,-2742452221280485),(0,5439393586742556),(-4127232725647234,0)]),((593,2275,1,0),[(66026219018932111,68384298269608258),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,-2431991356792132),(0,5439393586742556),(-4305441243766195,0)]),((593,2322,0,0),[(56593902016227524,61310060517579817),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-3995243389496080,-2152720621883098),(-5439393586742557,-2719696793371279),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-3132481963409281,0)]),((593,2322,1,0),[(56593902016227524,61310060517579817),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2351433848961490),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2464516713588973,0)]),((593,2322,3,0),[(56593902016227524,61310060517579817),(308613621932240706,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2254068907321502),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4239235446940087,0)]),((593,2322,7,0),[(56593902016227524,61310060517579817),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-2981665419087898,-2152720621883098),(-2719696793371279,0),(-6650376218321405,-6458161865649292),(5439393586742556,8620637644613244),(-2081702818927137,0)]),((593,2340,0,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-8598435979314218,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]),((593,2340,4,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4340335133679060),(0,5439393586742556),(-4305441243766195,0)]),((593,2340,5,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4340330810223418),(0,5439393586742556),(-4305441243766195,0)]),((593,2359,5,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4340206150585732),(0,5439393586742556),(-4305441243766195,0)]),((593,2359,6,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4340201827130090),(0,5439393586742556),(-4305441243766195,0)]),((593,2379,1,0),[(61310060517579817,63668139768255964),(307729342213237151,309497901651244261),(7074237752028440,10611356628042660),(5439393586742556,6119317785085375),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-6955522835249460),(0,2719696793371278),(-2152720621883098,0)]),((593,2380,0,0),[(61310060517579817,62489100142917890),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3767261088295421),(-679924198342820,0),(-8610882487532389,-7806107969095730),(0,2719696793371278),(-2152720621883098,0)]),((593,2380,1,0),[(61310060517579817,63668139768255964),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-6833162555389595),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((593,2381,0,0),[(61310060517579817,62489100142917890),(307729342213237151,311266461089251372),(0,7074237752028440),(5439393586742556,5779355685913965),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-8610882487532389,-7129522469300665),(0,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0593.rows batchQueries = true := by native_decide
theorem linksP593L2275S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2275S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2275S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP593L2275S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2275S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2275S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP593L2322S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2322S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2322S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP593L2322S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2322S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2322S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP593L2322S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2322S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2322S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP593L2322S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2322S7O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2322S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP593L2340S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2340S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2340S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP593L2340S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2340S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2340S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP593L2340S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2340S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2340S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP593L2341S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2341S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2341S5O0.localLedger at h
  simp at h
theorem linksP593L2359S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2359S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2359S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP593L2359S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2359S6O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2359S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP593L2379S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2379S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2379S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP593L2380S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2380S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2380S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP593L2380S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2380S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2380S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP593L2381S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2381S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2381S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0593Block0009
