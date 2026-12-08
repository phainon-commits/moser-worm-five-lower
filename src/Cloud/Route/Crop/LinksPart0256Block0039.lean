import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0039
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0039
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,12769,0,0),[(66026219018932111,67205258644270184),(157401789982632795,159170349420639905),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(-13185413809033971,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15607224508652455),(-4540555085048788,-2719696793371279),(-6304816820353118,-4305441243766195)]),((256,12769,1,0),[(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-6372120054336423,-4305441243766195)]),((256,12771,0,0),[(66026219018932111,67205258644270184),(159170349420639905,162707468296654125),(7074237752028440,10611356628042660),(-19037877553598949,-18537504936855964),(-13185413809033971,-12916323731298583),(-16454953279471061,-16318180760227671),(-16350301873921958,-15069044353181680),(-3747442367631229,-2719696793371279),(-4279627331278047,-2152720621883098)]),((256,12777,4,0),[(66026219018932111,70742377520284405),(155633230544625685,159170349420639905),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12721288323819885,-10763603109415486),(-17678029156913310,-16318180760227671),(-16764099092868222,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-621782817225459)]),((256,12777,8,0),[(66026219018932111,70742377520284405),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-17182642745533765,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]),((256,12779,0,0),[(66026219018932111,70742377520284405),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16658142859399081,-16318180760227671),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]),((256,12779,2,0),[(66026219018932111,70742377520284405),(159170349420639905,160938908858647015),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10822047582787768),(-16998104958570491,-16318180760227671),(-16442058573017974,-16145404664123229),(-4158828539480984,-2719696793371279),(-6043595792174642,-4305441243766195)]),((256,12779,4,0),[(66026219018932111,70742377520284405),(159170349420639905,160938908858647015),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-16516222410529631,-16145404664123229),(-2719696793371279,-319849968991494),(-5650909286553670,-4305441243766195)]),((256,12779,5,0),[(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-21419183238456833,-19037877553598949),(-12646094783289426,-10763603109415486),(-16998104958570491,-16318180760227671),(-16505649399756446,-16145404664123229),(-5282205709956340,-2873328267603753),(-4279517803735110,-3153166095777867)]),((256,12779,6,0),[(66026219018932111,70742377520284405),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16998104958570491,-16318180760227671),(-16516222410529631,-16145404664123229),(-5180830042632201,-2719696793371279),(-4305441243766195,-2152720621883098)]),((256,12779,8,0),[(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(-21419183238456833,-19037877553598949),(-12646094783289426,-10763603109415486),(-16998104958570491,-16318180760227671),(-16505649399756446,-16145404664123229),(-5175654145652456,-2719696793371279),(-4305441243766195,-2278427976986023)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L12767S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12767S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12767S2O0.localLedger at h
  simp at h
theorem linksP256L12767S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12767S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12767S3O0.localLedger at h
  simp at h
theorem linksP256L12769S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12769S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12769S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L12769S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12769S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12769S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L12771S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12771S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12771S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L12777S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12777S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12777S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L12777S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12777S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12777S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L12779S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12779S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12779S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L12779S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12779S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12779S1O0.localLedger at h
  simp at h
theorem linksP256L12779S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12779S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12779S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L12779S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12779S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12779S3O0.localLedger at h
  simp at h
theorem linksP256L12779S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12779S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12779S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L12779S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12779S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12779S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L12779S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12779S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12779S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L12779S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12779S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12779S7O0.localLedger at h
  simp at h
theorem linksP256L12779S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L12779S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L12779S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0039
