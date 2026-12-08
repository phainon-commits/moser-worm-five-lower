import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0066
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0066
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,26331,7,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2614103234780128)]),((768,26331,8,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-10427246186781783,-9687242798473938),(-18357953355256130,-17678029156913310),(-10763603109415486,-9946420273285496),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,26332,0,0),[(73100456770960552,75458536021636699),(348406209287400683,348848349146902460),(7074237752028440,10611356628042660),(-19377839652770359,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-6292007141860995,-4305441243766195)]),((768,26332,1,0),[(73100456770960552,75458536021636699),(348406209287400683,348848349146902460),(7074237752028440,10611356628042660),(-19377839652770359,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12905760088012623,-10763603109415486),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]),((768,26332,7,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2563544744499356)]),((768,26332,9,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(-10763603109415486,-9687242798473938),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2558646269256658)]),((768,26348,2,0),[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,8842797190035550),(-19037877553598949,-18697915454427540),(-10763603109415486,-10225422953944712),(-18017991256084720,-17678029156913310),(-12378143575827809,-11839963420357035),(-3399620991714099,-2719696793371279),(-4163625413516089,-3229080932824647)]),((768,26354,0,0),[(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10652385815897646,-9687242798473938),(-18017991256084720,-17678029156913310),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((768,26359,0,0),[(74279496396298625,75458536021636699),(347079789708895350,347521929568397128),(7074237752028440,8842797190035550),(-18357953355256130,-17937818580842235),(-10359967992812406,-10225422953944712),(-18017991256084720,-17678029156913310),(-11839963420357035,-11705418381489342),(-3859007699328272,-2719696793371279),(-3229080932824647,-2815776587821600)]),((768,26377,0,0),[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(-19037877553598949,-18060506002179032),(-10359967992812406,-10225422953944712),(-18017991256084720,-17678029156913310),(-11301783264886261,-11032693187150874),(-4079545190056918,-2719696793371279),(-3229080932824647,-2522719073445287)]),((768,26377,1,0),[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-18008681459971014),(-10494513031680099,-10225422953944712),(-18357953355256130,-17678029156913310),(-11301783264886261,-11032693187150874),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((768,26383,0,0),[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(-19037877553598949,-18357953355256130),(-9956332876209325,-9687242798473938),(-18102981780877573,-18017991256084720),(-11301783264886261,-10763603109415486),(-4079545190056918,-3399620991714099),(-3229080932824647,-2188171516997876)]),((768,26408,0,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(6632097892526662,7074237752028440),(-19037877553598949,-18357953355256130),(-10178599929338866,-9687242798473938),(-18017991256084720,-17678029156913310),(-11839963420357035,-11301783264886261),(-4759469388399738,-4079545190056918),(-3229080932824647,-2686779803550842)]),((768,26408,1,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(-19037877553598949,-18357953355256130),(-10225422953944712,-9687242798473938),(-18357953355256130,-17678029156913310),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-3229080932824647,-2370628550861314)]),((768,26409,0,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(-19037877553598949,-18357953355256130),(-9956332876209325,-9687242798473938),(-18102981780877573,-18017991256084720),(-11839963420357035,-11301783264886261),(-4759469388399738,-4079545190056918),(-3229080932824647,-2380119977147990)]),((768,26426,0,0),[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(-17678029156913310,-16998104958570491),(-9956332876209325,-9687242798473938),(-18357953355256130,-17678029156913310),(-11301783264886261,-11032693187150874),(-4079545190056918,-2719696793371279),(-3229080932824647,-2424818743881597)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L26331S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26331S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26331S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L26331S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26331S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26331S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L26332S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26332S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26332S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L26332S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26332S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26332S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L26332S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26332S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26332S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L26332S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26332S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26332S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L26348S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26348S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26348S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L26354S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26354S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26354S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L26359S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26359S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26359S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L26377S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26377S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26377S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L26377S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26377S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26377S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L26383S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26383S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26383S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L26408S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26408S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26408S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L26408S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26408S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26408S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L26409S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26409S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26409S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L26426S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26426S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26426S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0066
