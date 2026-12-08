import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0015
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,10837,20,0),[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-5439393586742557,-4759469388399738),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9024005967974398),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((784,10893,8,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(2719696793371278,4925711572092798),(-3670594384741659,-2152720621883098)]),((784,10893,9,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4154986428566882,-2152720621883098)]),((784,10949,2,0),[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-10225422953944712),(-7680257219380669,-5439393586742557),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,10950,2,0),[(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-10225422953944712),(-7643559727889033,-5439393586742557),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,10964,2,0),[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-1359848396685640,-373634477757344),(-10655189576881662,-10225422953944712),(-6503971760482964,-5439393586742557),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,10975,2,0),[(73100456770960552,74279496396298625),(350174768725407793,351943328163414903),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(-7702355842320221,-5439393586742557),(-12378143575827809,-11839963420357035),(0,2279616206711710),(-4206462212019756,-2152720621883098)]),((784,10975,5,0),[(73100456770960552,74279496396298625),(350174768725407793,351943328163414903),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(-7702355842320221,-5439393586742557),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,11001,0,0),[(72510936958291515,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-10763603109415486,-10494513031680099),(-4079545190056918,-2719696793371279),(-12109053498092422,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2234119041836161)]),((784,11002,0,0),[(72510936958291515,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-10763603109415486,-10494513031680099),(-4079545190056918,-2719696793371279),(-12109053498092422,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2182906989177465)]),((784,11002,6,0),[(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-10225422953944712),(-5236925438438847,-2719696793371279),(-12378143575827809,-11839963420357035),(2719696793371278,4855343728635059),(-4233045699612229,-2217075259118370)]),((784,11083,0,0),[(72510936958291515,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-11032693187150874,-10763603109415486),(0,2596219981091796),(-4166691464142403,-2152720621883098)]),((784,11345,0,0),[(73100456770960552,75458536021636699),(348848349146902460,349290489006404238),(12379916066049770,14148475504056880),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2870788957989856)]),((784,11345,1,0),[(73100456770960552,75458536021636699),(348406209287400683,348848349146902460),(12379916066049770,14148475504056880),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2883485506059339)]),((784,11380,0,0),[(70742377520284405,75458536021636699),(348848349146902460,349290489006404238),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-9418152720738551,-9149062643003164),(-6799241983428197,-5439393586742557),(-10225422953944712,-9956332876209325),(0,2422836439469615),(-3900204466991636,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L10837S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10837S20O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10837S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L10893S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10893S8O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10893S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L10893S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10893S9O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10893S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L10949S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10949S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10949S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L10950S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10950S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10950S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L10964S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10964S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10964S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L10975S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10975S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10975S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L10975S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L10975S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L10975S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L11001S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11001S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11001S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L11002S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11002S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11002S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L11002S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11002S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11002S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L11065S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11065S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11065S4O0.localLedger at h
  simp at h
theorem linksP784L11083S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11083S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11083S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L11345S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11345S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11345S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L11345S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11345S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11345S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L11380S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L11380S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L11380S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0015
