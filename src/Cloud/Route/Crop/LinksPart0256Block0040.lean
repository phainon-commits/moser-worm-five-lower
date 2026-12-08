import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0040
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0040
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,12787,0,0),[(66026219018932111,70742377520284405),(160054629139643460,160496768999145237),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12808648068527707,-10763603109415486),(-16488161809813376,-16318180760227671),(-15607224508652455,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,12787,2,0),[(66026219018932111,70742377520284405),(160054629139643460,160938908858647015),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(-12900917817693274,-10763603109415486),(-16998104958570491,-16318180760227671),(-15607224508652455,-15069044353181680),(-4710846635310802,-2719696793371279),(-4305441243766195,-3091394723288853)]),((256,12787,3,0),[(66026219018932111,70742377520284405),(160054629139643460,160938908858647015),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-12704674724938500,-10763603109415486),(-16998104958570491,-16318180760227671),(-15607224508652455,-15069044353181680),(-4766697035297719,-2719696793371279),(-4305441243766195,-3047434546894134)]),((256,12787,4,0),[(70742377520284405,75458536021636699),(160054629139643460,160938908858647015),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-11975126172949618,-10763603109415486),(-16998104958570491,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,12793,2,0),[(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-9508715785789328),(-16998104958570491,-16318180760227671),(-15890111814206254,-15069044353181680),(-2719696793371279,0),(-6232504142432296,-4305441243766195)]),((256,12793,4,0),[(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-9508715785789328),(-16998104958570491,-16318180760227671),(-15890111814206254,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,12793,6,0),[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-976155579520525)]),((256,12793,7,0),[(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-9508715785789328),(-16998104958570491,-16318180760227671),(-15890111814206254,-15069044353181680),(-2719696793371279,0),(-3738071277526596,-2152720621883098)]),((256,12793,9,0),[(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-9508715785789328),(-16998104958570491,-16318180760227671),(-15890111814206254,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,12793,11,0),[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-50017337749546)]),((256,12793,12,0),[(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-9508715785789328),(-16998104958570491,-16318180760227671),(-15890111814206254,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,12793,14,0),[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-2152720621883098,-133960831924031)]),((256,12799,0,0),[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(-12136504919405081,-10763603109415486),(-16658142859399081,-16318180760227671),(-16145404664123229,-15069044353181680),(-5270401955476987,-2719696793371279),(-6458161865649292,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L12787S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12787S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12787S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L12787S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12787S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12787S1O0.localLedger at h
  simp at h
theorem linksP256L12787S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12787S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12787S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L12787S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12787S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12787S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L12787S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12787S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12787S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L12793S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12793S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12793S0O0.localLedger at h
  simp at h
theorem linksP256L12793S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12793S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12793S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L12793S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12793S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12793S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L12793S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12793S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12793S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L12793S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12793S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12793S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L12793S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12793S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12793S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L12793S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12793S11O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12793S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L12793S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12793S12O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12793S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L12793S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12793S14O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12793S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L12799S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12799S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12799S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L12799S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12799S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12799S4O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0040
