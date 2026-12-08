import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0593Block0002
import Cloud.Route.Crop.Target0593
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0593Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((593,954,3,0),[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-6172601943932626,-5381801554707744),(-679924198342820,0),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((593,1057,3,0),[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-20305109423947)]),((593,1057,4,0),[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-2152720621883098,-215146681974683)]),((593,1058,1,0),[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6330353311104219,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((593,1150,9,0),[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-5261244155850707,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((593,1189,5,0),[(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,-171162005997992)]),((593,1196,12,0),[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5301772229041399,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((593,1366,0,0),[(61899580330248853,62489100142917890),(334257733783343802,335142013502347357),(3537118876014220,5305678314021330),(4079545190056917,4249526239642621),(-4797447613553405,-4305441243766195),(-1529829446271345,-1359848396685640),(-5112711476972357,-4843621399236970),(0,679924198342819),(-1905146581439466,-1076360310941549)]),((593,1387,0,0),[(59541501079572706,60131020892241743),(335142013502347357,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-4574531321501583,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4574531321501583),(0,2719696793371278),(-1679054350930421,0)]),((593,1387,1,0),[(58951981266903670,59541501079572706),(335142013502347357,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-4574531321501583,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4574531321501583),(0,2518023080041837),(-1517934291237554,0)]),((593,1394,0,0),[(61310060517579817,63668139768255964),(334699873642845579,335142013502347357),(0,3537118876014220),(1359848396685639,2719696793371278),(-4574531321501583,-4305441243766195),(-5370019417506602,-2719696793371279),(-4843621399236970,-4574531321501583),(0,2719696793371278),(-1859331642574211,0)]),((593,1394,1,0),[(61310060517579817,63668139768255964),(334699873642845579,335142013502347357),(0,3537118876014220),(0,1359848396685639),(-4574531321501583,-4305441243766195),(-5439393586742557,-2719696793371279),(-4843621399236970,-4574531321501583),(0,2719696793371278),(-2029074834545596,0)]),((593,1447,1,0),[(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,-1019886297514230),(-5381801554707744,-4880924895094463),(0,679924198342819),(-1076360310941549,-325461093839228)]),((593,1473,2,0),[(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,-169194833680756)]),((593,1485,1,0),[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,-284978416932780)]),((593,1493,5,0),[(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-2039772595028460,-1359848396685640),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-2152720621883098,-167546876505109)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0593.rows batchQueries = true := by native_decide
theorem linksP593L954S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L954S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L954S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP593L1057S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1057S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1057S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP593L1057S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1057S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1057S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP593L1058S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1058S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1058S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP593L1150S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1150S9O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1150S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP593L1189S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1189S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1189S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP593L1196S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1196S12O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1196S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP593L1366S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1366S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1366S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP593L1387S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1387S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1387S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP593L1387S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1387S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1387S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP593L1394S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1394S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1394S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP593L1394S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1394S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1394S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP593L1447S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1447S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1447S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP593L1473S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1473S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1473S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP593L1485S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1485S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1485S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP593L1493S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1493S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1493S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0593Block0002
