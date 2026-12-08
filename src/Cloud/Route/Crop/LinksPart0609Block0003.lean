import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0609Block0003
import Cloud.Route.Crop.Target0609
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0609Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((609,1824,0,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(2719696793371278,5439393586742556),(-8180635961019146,-4305441243766195),(-679924198342820,0),(-4305441243766195,0)]),((609,1824,3,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,-1280866248004651),(-2719696793371279,0),(-4305441243766195,0)]),((609,1824,5,0),[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,-162373141253186),(-2719696793371279,0),(-4305441243766195,0)]),((609,1836,0,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-4036351166030808),(0,1359848396685639),(-6458161865649292,-4360733917975257),(-2719696793371279,0),(-2152720621883098,0)]),((609,1839,0,0),[(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(0,7074237752028440),(6119317785085375,6799241983428195),(-4305441243766195,-4036351166030808),(0,2719696793371278),(-6458161865649292,-4604237424931687),(-679924198342820,0),(-2152720621883098,0)]),((609,1865,0,0),[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2605824537801110),(-5439393586742557,0),(-7603629732728855,0)]),((609,1865,1,0),[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2734829248407213),(-10878787173485114,-5439393586742557),(-4417912339420294,0)]),((609,1874,0,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4445750349724966),(-4186195293120649,0),(-2455633453395978,0)]),((609,1874,1,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4340219841528600),(-5439393586742557,0),(-4305441243766195,0)]),((609,1880,0,0),[(61310060517579817,63668139768255964),(311266461089251372,325414936593308252),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,7097216888165642),(-12457562573672651,-8610882487532389),(-10268482410413956,0),(-6842713789479323,0)]),((609,1880,1,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2402565917690804),(-10878787173485114,0),(-8610882487532389,0)]),((609,1880,2,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-167100119422074),(-10878787173485114,0),(-8610882487532389,0)]),((609,1894,0,0),[(68384298269608258,69563337894946331),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-7378807157026758),(-2719696793371279,0),(-1641134762643901,0)]),((609,1899,0,0),[(69563337894946331,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8499052479285243,8839014578456653),(-4305441243766195,-3767261088295421),(1186946379935616,2719696793371278),(-8092322173766262,-7117337530148852),(-2719696793371279,0),(-1575494617930991,0)]),((609,1899,1,0),[(69563337894946331,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(8159090380113834,8499052479285243),(-4305441243766195,-3767261088295421),(497719816418477,2719696793371278),(-8238869305640898,-6815201479499701),(-2719696793371279,0),(-1640421392462926,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0609.rows batchQueries = true := by native_decide
theorem linksP609L1824S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1824S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1824S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP609L1824S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1824S3O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1824S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP609L1824S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1824S5O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1824S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP609L1836S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1836S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1836S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP609L1839S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1839S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1839S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP609L1865S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1865S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1865S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP609L1865S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1865S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1865S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP609L1874S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1874S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1874S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP609L1874S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1874S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1874S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP609L1880S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1880S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1880S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP609L1880S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1880S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1880S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP609L1880S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1880S2O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1880S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP609L1880S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1880S3O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1880S3O0.localLedger at h
  simp at h
theorem linksP609L1894S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1894S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1894S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP609L1899S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1899S0O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1899S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP609L1899S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P609L1899S1O0.localLedger k = some b → Target0609.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P609L1899S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0609Block0003
