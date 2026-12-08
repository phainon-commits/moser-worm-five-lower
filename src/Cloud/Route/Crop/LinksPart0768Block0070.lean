import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0070
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0070
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,26497,9,0),[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12354200278480886,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,26497,10,0),[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12158086889395381,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3233258832126964)]),((768,26497,11,0),[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9137749600739207),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,26497,12,0),[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8802856167840414),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,26497,13,0),[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9299041157505884),(-5439393586742557,-4079545190056918),(-4305441243766195,-2823354884986569)]),((768,26497,14,0),[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8802856167840414),(-4079545190056918,-2719696793371279),(-4305441243766195,-2351413672835160)]),((768,26497,15,0),[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9617404578332377),(-5439393586742557,-4079545190056918),(-2152720621883098,-1143345770935146)]),((768,26497,16,0),[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9448034644698108),(-4079545190056918,-2719696793371279),(-2152720621883098,-971423557320054)]),((768,26497,17,0),[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8802856167840414),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,26497,18,0),[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9521154367672155),(-2719696793371279,-1359848396685640),(-2152720621883098,-1012043143655174)]),((768,26497,19,0),[(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9589874253954246),(-1359848396685640,0),(-2152720621883098,-1051632306395552)]),((768,26501,4,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4054687301697669,-2152720621883098)]),((768,26501,5,0),[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4199022986011281,-2152720621883098)]),((768,26501,8,0),[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2753149891691356)]),((768,26501,10,0),[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2799145695117646)]),((768,26510,3,0),[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-6056937255710765,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L26497S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26497S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26497S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L26497S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26497S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26497S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L26497S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26497S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26497S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L26497S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26497S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26497S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L26497S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26497S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26497S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L26497S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26497S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26497S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L26497S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26497S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26497S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L26497S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26497S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26497S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L26497S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26497S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26497S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L26497S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26497S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26497S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L26497S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26497S19O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26497S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L26501S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26501S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26501S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L26501S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26501S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26501S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L26501S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26501S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26501S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L26501S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26501S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26501S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L26510S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L26510S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L26510S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0070
