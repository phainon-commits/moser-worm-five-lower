import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0004
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,1673,3,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-14811998342001762,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((784,1673,5,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-16347022532817291,-12916323731298583),(0,5439393586742556),(-8578833431432140,-4305441243766195)]),((784,1673,6,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-17133839578243757,-12916323731298583),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((784,1673,8,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-5439393586742557,0),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-17133839578243757,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]),((784,1683,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-11301783264886261,-10763603109415486),(-10878787173485114,-5439393586742557),(-12843541958440574,-8610882487532389),(0,5439393586742556),(-4305441243766195,-151635118589654)]),((784,1683,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-11839963420357035,-11301783264886261),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-199838046121325)]),((784,1683,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-245972920704109)]),((784,1683,3,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-12916323731298583,-12378143575827809),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-294176568811721)]),((784,1690,0,0),[(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-11839963420357035,-11301783264886261),(-10878787173485114,-5439393586742557),(-12916323731298583,-8772375805562371),(0,5439393586742556),(-4305441243766195,-199838046121325)]),((784,1690,1,0),[(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(-10878787173485114,-5439393586742557),(-12916323731298583,-9092718648497085),(0,5439393586742556),(-4305441243766195,-245972920704109)]),((784,1690,2,0),[(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-12916323731298583,-12378143575827809),(-10878787173485114,-5439393586742557),(-12916323731298583,-9414251162309366),(0,5439393586742556),(-4305441243766195,-294176568811721)]),((784,1697,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-10878787173485114,-5439393586742557),(-12488660469531600,-8610882487532389),(0,5439393586742556),(-4305441243766195,-103431470482041)]),((784,1705,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4598215571797937),(0,5439393586742556),(-4305441243766195,-103154769320936)]),((784,1705,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(-10878787173485114,-5439393586742557),(-8610882487532389,-5138001170463876),(0,5439393586742556),(-4305441243766195,-148553935868592)]),((784,1705,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10225422953944712,-9687242798473938),(-10878787173485114,-5439393586742557),(-8610882487532389,-5696205410741851),(0,5439393586742556),(-4305441243766195,-193953102416248)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L1673S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1673S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1673S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L1673S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1673S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1673S4O0.localLedger at h
  simp at h
theorem linksP784L1673S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1673S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1673S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L1673S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1673S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1673S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L1673S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1673S8O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1673S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L1683S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1683S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1683S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L1683S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1683S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1683S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L1683S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1683S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1683S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L1683S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1683S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1683S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L1690S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1690S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1690S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L1690S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1690S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1690S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L1690S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1690S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1690S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L1697S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1697S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1697S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L1705S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1705S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1705S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L1705S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1705S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1705S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L1705S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1705S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1705S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0004
