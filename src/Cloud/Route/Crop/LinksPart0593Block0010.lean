import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0593Block0010
import Cloud.Route.Crop.Target0593
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0593Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((593,2381,1,0),[(61310060517579817,63668139768255964),(304192223337222931,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-6490420609348190),(0,2719696793371278),(-2152720621883098,0)]),((593,2402,0,0),[(62489100142917890,63078619955586927),(307729342213237151,311266461089251372),(3537118876014220,7074237752028440),(7649147231356719,7819128280942424),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-8610882487532389,-8154617404963930),(0,1359848396685639),(-2152720621883098,0)]),((593,2402,1,0),[(62489100142917890,63078619955586927),(307729342213237151,311266461089251372),(3537118876014220,7074237752028440),(7479166181771014,7649147231356719),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-8610882487532389,-8128034637947398),(0,1359848396685639),(-2152720621883098,0)]),((593,2420,0,0),[(61899580330248853,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(-4305441243766195,-4036351166030808),(-339962099171410,0),(-6437533217628114,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]),((593,2420,2,0),[(61310060517579817,61899580330248853),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(-4305441243766195,-4036351166030808),(-679924198342820,-339962099171410),(-6316266051469804,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]),((593,2422,1,0),[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-4305441243766195,-2921929673630454),(0,2719696793371278),(-2152720621883098,0)]),((593,2422,2,0),[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-4305441243766195,-2921929673630454),(0,2719696793371278),(-2152720621883098,0)]),((593,2432,0,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-4305441243766195,-2288482893658076),(0,5439393586742556),(-4305441243766195,0)]),((593,2451,0,0),[(60131020892241743,61310060517579817),(304192223337222931,311266461089251372),(5305678314021330,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-7226113512380687),(2719696793371278,5439393586742556),(-2649144842760773,0)]),((593,2451,1,0),[(60131020892241743,61310060517579817),(304192223337222931,311266461089251372),(5305678314021330,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-7226138732538600),(0,2719696793371278),(-3448393264310662,0)]),((593,2451,2,0),[(58951981266903670,60131020892241743),(304192223337222931,311266461089251372),(5305678314021330,7074237752028440),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-5824213564822408),(0,2719696793371278),(-3422206814061339,0)]),((593,2459,0,0),[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5413759818239505,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]),((593,2459,1,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8610882487532389,-4344806307389114),(0,5439393586742556),(-4305441243766195,0)]),((593,2459,3,0),[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,-366149134888684),(0,5439393586742556),(-4305441243766195,0)]),((593,2467,0,0),[(58951981266903670,60131020892241743),(311266461089251372,318340698841279812),(0,7074237752028440),(8839014578456653,9178976677628063),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-6324933138880685),(0,2719696793371278),(-2152720621883098,0)]),((593,2467,1,0),[(58951981266903670,60131020892241743),(311266461089251372,318340698841279812),(0,7074237752028440),(8839014578456653,9178976677628063),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-6324933138880685),(0,2719696793371278),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0593.rows batchQueries = true := by native_decide
theorem linksP593L2381S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2381S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2381S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP593L2402S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2402S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2402S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP593L2402S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2402S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2402S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP593L2420S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2420S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2420S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP593L2420S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2420S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2420S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP593L2422S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2422S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2422S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP593L2422S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2422S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2422S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP593L2432S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2432S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2432S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP593L2451S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2451S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2451S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP593L2451S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2451S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2451S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP593L2451S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2451S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2451S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP593L2459S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2459S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2459S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP593L2459S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2459S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2459S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP593L2459S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2459S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2459S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP593L2467S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2467S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2467S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP593L2467S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2467S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2467S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0593Block0010
