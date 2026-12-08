import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0002Block0001
import Cloud.Route.Crop.Target0002
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0002Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((2,377,2,0),[(70742377520284405,75458536021636699),(14148475504056880,21222713256085320),(0,3537118876014220),(-25837119537027145,-24477271140341506),(-6277473125143545,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-5635658296775541),(-10878787173485114,-8159090380113836),(0,2152720621883097)]),((2,379,0,0),[(70742377520284405,73100456770960552),(21222713256085320,28296951008113761),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-11021291874334222,-8610882487532389),(-8839014578456656,-8159090380113836),(0,2152720621883097)]),((2,379,1,0),[(70742377520284405,73100456770960552),(21222713256085320,28296951008113761),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-10943934444254804,-8610882487532389),(-8839014578456656,-8159090380113836),(0,2152720621883097)]),((2,379,2,0),[(70742377520284405,75458536021636699),(14148475504056880,21222713256085320),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5433258603186167),(-10878787173485114,-8159090380113836),(0,2152720621883097)]),((2,380,0,0),[(70742377520284405,73100456770960552),(21222713256085320,28296951008113761),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-11088566285279912,-8610882487532389),(-8839014578456656,-8159090380113836),(0,2152720621883097)]),((2,380,1,0),[(70742377520284405,75458536021636699),(21222713256085320,28296951008113761),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11334074434502477,-8610882487532389),(-10878787173485114,-8159090380113836),(0,2152720621883097)]),((2,537,0,0),[(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6458161865649292,-5381801554707744),(-21757574346970227,-19037877553598949),(-10229189404385074,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((2,537,1,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6458161865649292,-4982920978303269),(-19037877553598949,-16318180760227671),(-10317714320388490,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((2,540,0,0),[(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-5381801554707744,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-6553964598650537),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((2,540,1,0),[(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6458161865649292,-5381801554707744),(-21757574346970227,-19037877553598949),(-8610882487532389,-7278160712554282),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((2,548,0,0),[(60131020892241743,61310060517579817),(14148475504056880,21222713256085320),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-8610882487532389,-5439841784977472),(-19037877553598949,-16318180760227671),(-12327259385221986,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((2,548,2,0),[(56593902016227524,61310060517579817),(14148475504056880,21222713256085320),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-8610882487532389,-6701209968611401),(-16318180760227671,-10998774596773309),(-10835922993095712,-8610882487532389),(-2719696793371279,0),(0,2152720621883097)]),((2,548,3,0),[(56593902016227524,61310060517579817),(21222713256085320,28296951008113761),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-8610882487532389,-5625267591715272),(-16318180760227671,-10878787173485114),(-12112517666925795,-8610882487532389),(-2719696793371279,0),(0,2152720621883097)]),((2,553,0,0),[(63668139768255964,66026219018932111),(14148475504056880,21222713256085320),(3537118876014220,5305678314021330),(-23117422743655867,-21757574346970227),(-8409573025340808,-5106382298200034),(-19037877553598949,-16318180760227671),(-11558891245597051,-8610882487532389),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((2,553,1,0),[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12852264530198865,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((2,553,2,0),[(61310060517579817,66026219018932111),(14148475504056880,21222713256085320),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-8610882487532389,-6400551098640027),(-16318180760227671,-10878787173485114),(-10958740838677718,-8610882487532389),(-2719696793371279,-1359848396685640),(0,2035302051822354)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0002.rows batchQueries = true := by native_decide
theorem linksP2L377S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L377S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L377S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP2L379S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L379S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L379S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP2L379S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L379S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L379S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP2L379S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L379S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L379S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP2L380S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L380S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L380S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP2L380S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L380S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L380S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP2L537S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L537S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L537S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP2L537S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L537S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L537S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP2L540S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L540S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L540S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP2L540S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L540S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L540S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP2L548S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L548S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L548S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP2L548S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L548S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L548S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP2L548S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L548S3O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L548S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP2L553S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L553S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L553S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP2L553S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L553S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L553S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP2L553S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L553S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L553S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0002Block0001
