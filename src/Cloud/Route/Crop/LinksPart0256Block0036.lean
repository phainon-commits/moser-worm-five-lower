import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0036
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0036
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,12343,1,0),[(62489100142917890,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-14970941541778743,-12916323731298583),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]),((256,12353,1,0),[(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-2496839588546566),(-2719696793371279,0),(-2152720621883098,0)]),((256,12353,2,0),[(56593902016227524,61310060517579817),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-3831875853445170),(-2719696793371279,0),(-2152720621883098,0)]),((256,12353,3,0),[(56593902016227524,61310060517579817),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-762565341577060),(-2719696793371279,0),(-2152720621883098,0)]),((256,12542,0,0),[(63668139768255964,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,7958517471031995),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12719238285269506,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,12550,0,0),[(63668139768255964,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-11761703829200262,-8610882487532389),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]),((256,12550,1,0),[(63668139768255964,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-21757574346970227,-19037877553598949),(-11789080670903092,-8610882487532389),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]),((256,12550,2,0),[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-11530476053964134,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,12550,3,0),[(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-12138729337333032,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,12550,4,0),[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-11962705605465301,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,12550,5,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-10778583883215971,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((256,12550,7,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-4305441243766195,-2279077215908305),(-16318180760227671,-10878787173485114),(-11065051730617515,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L12343S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12343S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12343S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L12343S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12343S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12343S4O0.localLedger at h
  simp at h
theorem linksP256L12353S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12353S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12353S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L12353S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12353S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12353S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L12353S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12353S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12353S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L12542S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12542S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12542S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L12544S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12544S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12544S5O0.localLedger at h
  simp at h
theorem linksP256L12550S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12550S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12550S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L12550S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12550S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12550S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L12550S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12550S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12550S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L12550S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12550S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12550S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L12550S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12550S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12550S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L12550S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12550S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12550S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L12550S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12550S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12550S6O0.localLedger at h
  simp at h
theorem linksP256L12550S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12550S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12550S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L12720S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12720S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12720S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0036
