import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0035
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0035
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,12087,2,0),[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-11241275782596672,-10763603109415486),(-16318180760227671,-14958332363542032),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((256,12112,0,0),[(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16447623581005523,-12916323731298583),(-1359848396685640,-679924198342820),(-2152720621883098,0)]),((256,12112,1,0),[(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16858396542730016,-12916323731298583),(-1359848396685640,-679924198342820),(-2152720621883098,0)]),((256,12112,2,0),[(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9676950091741559),(-1359848396685640,0),(-2152720621883098,0)]),((256,12112,6,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-16789492189007188,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]),((256,12121,0,0),[(64847179393594037,66026219018932111),(152096111668611465,155633230544625685),(7074237752028440,7958517471031995),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-14260904024527511,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((256,12121,2,0),[(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-14858976290434790,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((256,12121,5,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-13988065871038241,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((256,12121,6,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-10824963033042542),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((256,12121,7,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-14044309705488605,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((256,12289,1,0),[(64847179393594037,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-10878787173485114,-8159090380113836),(-13922378168313266,-12916323731298583),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L12087S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12087S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12087S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L12112S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12112S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12112S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L12112S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12112S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12112S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L12112S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12112S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12112S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L12112S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12112S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12112S3O0.localLedger at h
  simp at h
theorem linksP256L12112S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12112S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12112S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L12112S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12112S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12112S7O0.localLedger at h
  simp at h
theorem linksP256L12121S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12121S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12121S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L12121S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12121S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12121S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L12121S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12121S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12121S4O0.localLedger at h
  simp at h
theorem linksP256L12121S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12121S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12121S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L12121S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12121S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12121S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L12121S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12121S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12121S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L12121S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12121S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12121S8O0.localLedger at h
  simp at h
theorem linksP256L12289S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12289S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12289S0O0.localLedger at h
  simp at h
theorem linksP256L12289S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12289S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12289S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0035
