import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0017
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0017
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,7989,2,0),[(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-16990464421658671,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((256,7989,4,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-16399557562902524,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((256,7989,6,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-16326081875413929,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((256,8214,0,0),[(62489100142917890,63668139768255964),(159170349420639905,162707468296654125),(7074237752028440,7958517471031995),(-14958332363542032,-13598483966856393),(-12916323731298583,-11241876022355007),(-10878787173485114,-8159090380113836),(-16112001645831007,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,8214,1,0),[(62489100142917890,63668139768255964),(155633230544625685,159170349420639905),(7074237752028440,7958517471031995),(-14958332363542032,-13598483966856393),(-12916323731298583,-11794995878797665),(-10878787173485114,-8547147545605841),(-15939647807227627,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,8255,0,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(10611356628042660,12379916066049770),(-16318180760227671,-14958332363542032),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-14870003984626354,-12916323731298583),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,8390,0,0),[(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12588457354970369,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,8392,2,0),[(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4461160586785917),(-21757574346970227,-16318180760227671),(-16857986535019940,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,8392,4,0),[(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12843276786494514,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,8392,5,0),[(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12434001902150070,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,8392,6,0),[(56593902016227524,61310060517579817),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-6345450097631105,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5417165260133736),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,8621,0,0),[(64847179393594037,66026219018932111),(152096111668611465,155633230544625685),(7074237752028440,7958517471031995),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-14320088529390563,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((256,8621,2,0),[(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-14914586018057620,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L7989S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L7989S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L7989S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L7989S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L7989S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L7989S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L7989S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L7989S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L7989S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L8214S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8214S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8214S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L8214S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8214S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8214S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L8255S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8255S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8255S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L8255S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8255S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8255S1O0.localLedger at h
  simp at h
theorem linksP256L8255S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8255S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8255S2O0.localLedger at h
  simp at h
theorem linksP256L8258S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8258S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8258S0O0.localLedger at h
  simp at h
theorem linksP256L8390S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8390S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8390S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L8392S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8392S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8392S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L8392S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8392S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8392S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L8392S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8392S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8392S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L8392S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8392S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8392S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L8621S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8621S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8621S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L8621S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8621S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8621S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0017
